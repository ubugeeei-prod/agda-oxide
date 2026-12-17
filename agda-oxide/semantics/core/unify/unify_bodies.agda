{-# OPTIONS --safe --without-K #-}

module unify_bodies where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Model a checked syntax tree. A tag includes all observable metadata
-- at a node. Terms on binders are children too. The implementation
-- must establish that the tags agree and check every child.
data Code : Set where
  leaf : ℕ → Code
  node : ℕ → Code → Code → Code

data Copy : Code → Code → Set where
  shared : ∀ {a} → Copy a a
  pair : ∀ {k a b c d} → Copy a c → Copy b d →
         Copy (node k a b) (node k c d)

identical : ∀ {a b} → Copy a b → a ≡ b
identical shared = refl
identical (pair l r) rewrite identical l | identical r = refl

-- A capture can be another closure or a compound value. A selector
-- models an exactly saturated solved projection to a rigid variable.
-- Its meaning can change on rollback. The graph is a finite unfolding
-- of the portion visited by a successful comparison.
data Graph : Set where
  rigid : ℕ → Graph
  select : ℕ → Graph
  both : Graph → Graph → Graph
  close : Code → Graph → Graph

Solution : Set
Solution = ℕ → ℕ

observe : Solution → Graph → Graph
observe σ (rigid i) = rigid i
observe σ (select m) = rigid (σ m)
observe σ (both x y) = both (observe σ x) (observe σ y)
observe σ (close c env) = close c (observe σ env)

data Match (allows : ℕ → ℕ → Set) : Graph → Graph → Set where
  same : ∀ {x} → Match allows x x
  projection : ∀ {m i} → allows m i → Match allows (select m) (rigid i)
  reverse : ∀ {x y} → Match allows x y → Match allows y x
  components : ∀ {x y z w} → Match allows x z → Match allows y w →
               Match allows (both x y) (both z w)
  closure : ∀ {a b x y} → Copy a b → Match allows x y →
            Match allows (close a x) (close b y)

module Check {allows : ℕ → ℕ → Set} (σ : Solution)
             (valid : ∀ {m i} → allows m i → σ m ≡ i) where
  sound : ∀ {x y} → Match allows x y → observe σ x ≡ observe σ y
  sound same = refl
  sound (projection p) rewrite valid p = refl
  sound (reverse p) rewrite sound p = refl
  sound (components l r) rewrite sound l | sound r = refl
  sound (closure c env) rewrite identical c | sound env = refl

current : ∀ (σ : Solution) {x y} → Match (λ m i → σ m ≡ i) x y →
          observe σ x ≡ observe σ y
current σ = Check.sound {allows = λ m i → σ m ≡ i} σ (λ p → p)

-- An entry has checked the two code objects. Reuse it after a change
-- of solution or environment only with a fresh comparison of the
-- current captures. There is no saved observation of either closure.
reuse : ∀ {a b x y} → Copy a b → (σ : Solution) →
        Match (λ m i → σ m ≡ i) x y →
        observe σ (close a x) ≡ observe σ (close b y)
reuse code σ env = current σ (closure code env)

-- No projection was used anywhere in a retained pair. Its equality
-- therefore survives any later choice of solutions.
data Never (m i : ℕ) : Set where

retained : ∀ {x y} → Match Never x y → (σ : Solution) →
           observe σ x ≡ observe σ y
retained p σ = Check.sound {allows = Never} σ (λ ()) p
