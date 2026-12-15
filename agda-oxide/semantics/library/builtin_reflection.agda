{-# OPTIONS --safe --without-K #-}

module builtin_reflection where

open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (primQNameEquality)

module Alias where
  open import Agda.Builtin.Bool using () renaming (true to yes) public

renamed-constructor : primQNameEquality (quote Alias.yes) (quote true) ≡ true
renamed-constructor = refl

distinct-constructors : primQNameEquality (quote false) (quote true) ≡ false
distinct-constructors = refl
