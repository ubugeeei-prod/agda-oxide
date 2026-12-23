{-# OPTIONS --safe --without-K #-}

module html_terms where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- Markup children: a node that stays, or a fragment of further children.
data Children (Node : Set) : Set where
  end : Children Node
  node : Node → Children Node → Children Node
  fragment : Children Node → Children Node → Children Node

module _ {Node : Set} where
  -- A fragment's children take its place among its parent's children.
  flatten : Children Node → List Node
  flatten end = []
  flatten (node x rest) = x ∷ flatten rest
  flatten (fragment inner rest) = flatten inner ++ flatten rest

  _then_ : Children Node → Children Node → Children Node
  end then more = more
  node x rest then more = node x (rest then more)
  fragment inner rest then more = fragment inner (rest then more)

  -- Writing children in two groups or in one gives the same views.
  flatten-then : ∀ first second →
    flatten (first then second) ≡ flatten first ++ flatten second
  flatten-then end second = refl
  flatten-then (node x rest) second
    rewrite flatten-then rest second = refl
  flatten-then (fragment inner rest) second
    rewrite flatten-then rest second
          | ++-assoc (flatten inner) (flatten rest) (flatten second) = refl

  -- Wrapping children in a fragment changes nothing.
  flatten-fragment : ∀ children rest →
    flatten (fragment children rest) ≡ flatten (children then rest)
  flatten-fragment children rest rewrite flatten-then children rest = refl
