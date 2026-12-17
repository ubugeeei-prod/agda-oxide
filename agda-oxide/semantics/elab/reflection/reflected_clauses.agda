{-# OPTIONS --safe --without-K #-}

module reflected_clauses where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.List using (List; []; _∷_)

------------------------------------------------------------------------
-- A reflected copattern interleaves argument patterns with resolved
-- projections. Keep the arguments of the function and the arguments
-- following each projection separately, as in a written clause head.
module CopatternSpine (Arg Field : Set) where
  data Step : Set where
    arg : Arg → Step
    proj : Field → Step

  data Segment : Set where
    at-field : Field → List Arg → Segment

  data Head : Set where
    grouped : List Arg → List Segment → Head

  -- Fold from the right. Each projection claims the pending arguments
  -- to its right and starts an empty group on its left.
  prepend : Step → Head → Head
  prepend (arg a) (grouped pending fields) = grouped (a ∷ pending) fields
  prepend (proj f) (grouped pending fields) = grouped [] (at-field f pending ∷ fields)

  split : List Step → Head
  split [] = grouped [] []
  split (s ∷ ss) = prepend s (split ss)

  -- A left fold over the reversed input computes this right fold.
  reverse-onto : List Step → List Step → List Step
  reverse-onto [] ys = ys
  reverse-onto (s ∷ ss) ys = reverse-onto ss (s ∷ ys)

  scan : Head → List Step → Head
  scan h [] = h
  scan h (s ∷ ss) = scan (prepend s h) ss

  scan-suffix : ∀ ss rest →
    scan (grouped [] []) (reverse-onto ss rest) ≡ scan (split ss) rest
  scan-suffix [] rest = refl
  scan-suffix (s ∷ ss) rest = scan-suffix ss (s ∷ rest)

  scan-split : ∀ ss → scan (grouped [] []) (reverse-onto ss []) ≡ split ss
  scan-split ss = scan-suffix ss []

  emit : List Arg → List Step → List Step
  emit [] rest = rest
  emit (a ∷ args) rest = arg a ∷ emit args rest

  suffix : List Segment → List Step
  suffix [] = []
  suffix (at-field f args ∷ fields) = proj f ∷ emit args (suffix fields)

  flatten : Head → List Step
  flatten (grouped args fields) = emit args (suffix fields)

  prepend-step : ∀ s h → flatten (prepend s h) ≡ s ∷ flatten h
  prepend-step (arg a) (grouped args fields) = refl
  prepend-step (proj f) (grouped args fields) = refl

  -- Recover the exact spine, including positions of adjacent fields.
  round-trip : ∀ ss → flatten (split ss) ≡ ss
  round-trip [] = refl
  round-trip (s ∷ ss) rewrite prepend-step s (split ss) | round-trip ss = refl

  -- Every grouping is recovered too, including empty argument groups.
  recover : ∀ fields args → split (emit args (suffix fields)) ≡ grouped args fields
  recover [] [] = refl
  recover (at-field f after ∷ fields) [] rewrite recover fields after = refl
  recover fields (a ∷ args) rewrite recover fields args = refl

  inverse : ∀ h → split (flatten h) ≡ h
  inverse (grouped args fields) = recover fields args

  _++_ : List Arg → List Arg → List Arg
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  -- Copatterns.peel turns the innermost field into an auxiliary
  -- function. Its arguments before the projection precede those after
  -- it. Later projections keep their own groups.
  peel : Head → Head
  peel (grouped before []) = grouped before []
  peel (grouped before (at-field f after ∷ fields)) = grouped (before ++ after) fields

  drop-first-field : List Step → List Step
  drop-first-field [] = []
  drop-first-field (arg a ∷ ss) = arg a ∷ drop-first-field ss
  drop-first-field (proj f ∷ ss) = ss

  peel-group : ∀ before f after fields →
    flatten (grouped (before ++ after) fields) ≡
      drop-first-field (flatten (grouped before (at-field f after ∷ fields)))
  peel-group [] f after fields = refl
  peel-group (a ∷ before) f after fields rewrite peel-group before f after fields = refl

  no-fields : ∀ args → drop-first-field (emit args []) ≡ emit args []
  no-fields [] = refl
  no-fields (a ∷ args) rewrite no-fields args = refl

  peel-correct : ∀ h → flatten (peel h) ≡ drop-first-field (flatten h)
  peel-correct (grouped args []) rewrite no-fields args = refl
  peel-correct (grouped args (at-field f after ∷ fields)) = peel-group args f after fields

  peel-split : ∀ ss → flatten (peel (split ss)) ≡ drop-first-field ss
  peel-split ss rewrite peel-correct (split ss) | round-trip ss = refl

  -- After all projections are peeled, the final auxiliary receives
  -- exactly the argument subsequence of the original reflected spine.
  arguments : List Step → List Arg
  arguments [] = []
  arguments (arg a ∷ ss) = a ∷ arguments ss
  arguments (proj f ∷ ss) = arguments ss

  unchanged : ∀ ss → arguments (drop-first-field ss) ≡ arguments ss
  unchanged [] = refl
  unchanged (arg a ∷ ss) rewrite unchanged ss = refl
  unchanged (proj f ∷ ss) = refl

  peel-all : List Segment → List Arg → List Arg
  peel-all [] args = args
  peel-all (at-field f after ∷ fields) args = peel-all fields (args ++ after)

  order : ∀ fields args →
    arguments (flatten (grouped args fields)) ≡ peel-all fields args
  order [] [] = refl
  order [] (a ∷ args) rewrite order [] args = refl
  order (at-field f after ∷ fields) args with order fields (args ++ after)
  ... | eq rewrite peel-group args f after fields
                 | unchanged (flatten (grouped args (at-field f after ∷ fields))) = eq

  final-args : Head → List Arg
  final-args (grouped args fields) = peel-all fields args

  group-order : ∀ h → arguments (flatten h) ≡ final-args h
  group-order (grouped args fields) = order fields args

  argument-order : ∀ ss →
    arguments ss ≡ final-args (scan (grouped [] []) (reverse-onto ss []))
  argument-order ss rewrite scan-split ss with group-order (split ss)
  ... | eq rewrite round-trip ss = eq

module RecordEquivSpine where
  open CopatternSpine ℕ ℕ using (split; proj; arg; grouped; at-field; final-args)

  -- Reflection.RecordEquiv prefixes the inverse law with a projection
  -- and two variables in telescope order, followed here by two fields.
  law : ∀ f g h →
    split (proj f ∷ arg 1 ∷ arg 0 ∷ proj g ∷ proj h ∷ []) ≡
    grouped [] (at-field f (1 ∷ 0 ∷ []) ∷ at-field g [] ∷ at-field h [] ∷ [])
  law f g h = refl

  -- A prefix argument and an argument after a later field still reach
  -- the final auxiliary on the correct sides of the two variables.
  mixed : ∀ f g →
    final-args (split (arg 3 ∷ proj f ∷ arg 2 ∷ arg 1 ∷ proj g ∷ arg 0 ∷ [])) ≡
    3 ∷ 2 ∷ 1 ∷ 0 ∷ []
  mixed f g = refl

-- An enclosing slot keeps its absolute level when new binders move
-- its reflected index. A missing binding stays missing as well.
module NestedSlots where
  open import Agda.Builtin.Maybe using (Maybe; nothing)

  Slots : Set
  Slots = List (Maybe ℕ)

  lookup : Slots → ℕ → Maybe ℕ
  lookup [] i = nothing
  lookup (x ∷ xs) zero = x
  lookup (x ∷ xs) (suc i) = lookup xs i

  prepend : Slots → Slots → Slots
  prepend [] outer = outer
  prepend (x ∷ xs) outer = x ∷ prepend xs outer

  shift : Slots → ℕ → ℕ
  shift [] i = i
  shift (_ ∷ xs) i = suc (shift xs i)

  preserve : ∀ inner outer i →
    lookup (prepend inner outer) (shift inner i) ≡ lookup outer i
  preserve [] outer i = refl
  preserve (_ ∷ xs) outer i = preserve xs outer i
