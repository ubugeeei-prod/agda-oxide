{-# OPTIONS --cubical #-}

-- Paths in Cubical Agda, given by hand.
--
-- A path `x ≡ y` is a function from the interval `I` that is `x` at `i0`
-- and `y` at `i1`. Goals inside a path abstraction `λ i → ?` carry a
-- boundary: the values the hole must take at the ends. Neither Agda's
-- auto nor ag2o's search writes path abstractions yet, so give each
-- answer yourself; the goal and its boundary say what fits.

module cubical_paths where

open import Agda.Primitive.Cubical using (I; i0; i1) renaming (primINeg to ~_)
open import Agda.Builtin.Cubical.Path using (_≡_)

module _ {A B : Set} where

  -- 1. The constant path: `λ i → x`.
  refl : {x : A} → x ≡ x
  refl {x} = ?

  -- 2. Reverse a path by reversing the interval: `λ i → p (~ i)`.
  sym : {x y : A} → x ≡ y → y ≡ x
  sym p = ?

  -- 3. Apply a function along a path.
  cong : (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f p = ?

  -- 4. Function extensionality is a program: a path of functions is a
  --    function into paths, with the arguments swapped.
  funExt : {f g : A → B} → ((x : A) → f x ≡ g x) → f ≡ g
  funExt h = ?

  -- 5. Inside a path abstraction the goal is a point of `A` with a
  --    boundary: `x` at `i0` and `y` at `i1`.
  inside : {x y : A} → x ≡ y → x ≡ y
  inside p = λ i → {! !}
