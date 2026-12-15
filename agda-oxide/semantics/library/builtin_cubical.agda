{-# OPTIONS --safe --without-K --erased-cubical #-}

module builtin_cubical where

open import Agda.Primitive.Cubical using (primINeg; i0; i1)
open import Agda.Builtin.Cubical.Path using (_≡_)

reverse : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
reverse path i = path (primINeg i)

start : ∀ {A : Set} {x y : A} (path : x ≡ y) → reverse path i0 ≡ y
start path i = reverse path i0

finish : ∀ {A : Set} {x y : A} (path : x ≡ y) → reverse path i1 ≡ x
finish path i = reverse path i1
