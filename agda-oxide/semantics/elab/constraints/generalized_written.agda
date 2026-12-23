{-# OPTIONS --safe --without-K #-}

module generalized_written where

open import Agda.Builtin.Equality using (_≡_; refl)

module WrittenArguments where
  module Names where
    variable
      A : Set
      x : A
  open Names using (A; x)
  open Names using () renaming (x to other)
  variable
    y : A
    xy : x ≡ y

  ident : {B : Set} → B → B
  ident v = v

  alias : ident {B = x ≡ x} ≡ ident {B = other ≡ other}
  alias = refl

  shared : ident {B = x ≡ y} xy ≡ ident {B = x ≡ y} xy
  shared = refl
