{-# OPTIONS --safe --without-K #-}

module aggregate where

open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- After filtering, selected calls form a forest of disjoint siblings.
-- A call carries its inclusive duration, its children and its siblings.
data Calls : Set where
  done : Calls
  call : Nat → Calls → Calls → Calls

outer : Calls → Nat
outer done = 0
outer (call n children rest) = n + outer rest

-- In start order, longer calls first on ties, every child of a charged
-- call ends at or before the previous finish. Model that test explicitly.
data Visit : Set where
  contained : Visit
  fresh : Nat → Visit

nested : Calls → List Visit → List Visit
nested done tail = tail
nested (call n children rest) tail =
  contained ∷ nested children (nested rest tail)

visits : Calls → List Visit
visits done = []
visits (call n children rest) = fresh n ∷ nested children (visits rest)

charge : List Visit → Nat
charge [] = 0
charge (fresh n ∷ rest) = n + charge rest
charge (contained ∷ rest) = charge rest

skip-children : ∀ calls tail → charge (nested calls tail) ≡ charge tail
skip-children done tail = refl
skip-children (call n children rest) tail
  rewrite skip-children children (nested rest tail)
        | skip-children rest tail = refl

once : ∀ calls → charge (visits calls) ≡ outer calls
once done = refl
once (call n children rest)
  rewrite skip-children children (visits rest) | once rest = refl
