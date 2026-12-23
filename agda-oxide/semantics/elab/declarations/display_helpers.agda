{-# OPTIONS --safe --without-K #-}

module display_helpers where

open import Agda.Builtin.List using (List; []; _∷_)

-- The variables in the patterns of a display form may recur, and the right
-- side may repeat and permute them. Both sides are compared as sets.

data _∈_ {A : Set} (x : A) : List A → Set where
  here : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

_⊆_ : ∀ {A : Set} → List A → List A → Set
xs ⊆ ys = ∀ {x} → x ∈ xs → x ∈ ys

record SameSet {A : Set} (patterns right : List A) : Set where
  constructor same
  field
    bound : right ⊆ patterns
    used : patterns ⊆ right

-- Repeating a variable on either side does not matter.
repeat : ∀ {A : Set} {x : A} {xs ys} → x ∈ xs → SameSet xs ys →
  SameSet (x ∷ xs) ys
repeat {A} {x} {xs} {ys} member (same bound used) = same (λ p → there (bound p)) from
  where
  from : (x ∷ xs) ⊆ ys
  from here = used member
  from (there p) = used p

symmetric : ∀ {A : Set} {xs ys : List A} → SameSet xs ys → SameSet ys xs
symmetric (same bound used) = same used bound

transitive : ∀ {A : Set} {xs ys zs : List A} →
  SameSet xs ys → SameSet ys zs → SameSet xs zs
transitive (same bound₁ used₁) (same bound₂ used₂) =
  same (λ p → bound₁ (bound₂ p)) (λ p → used₂ (used₁ p))

swap : ∀ {A : Set} {x y : A} {xs} → SameSet (x ∷ y ∷ xs) (y ∷ x ∷ xs)
swap {A} = same exchange exchange
  where
  exchange : ∀ {x y : A} {xs} → (x ∷ y ∷ xs) ⊆ (y ∷ x ∷ xs)
  exchange here = there here
  exchange (there here) = here
  exchange (there (there p)) = there (there p)

-- A right side that uses an unbound variable is no display of the patterns.
data ⊥ : Set where

unbound : ∀ {A : Set} {x : A} {patterns right} → x ∈ right →
  (x ∈ patterns → ⊥) → SameSet patterns right → ⊥
unbound member absent (same bound _) = absent (bound member)

-- Owners, transport endpoints, and cycles are covered by the executable cases.
