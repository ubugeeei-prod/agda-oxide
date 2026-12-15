{-# OPTIONS --safe --without-K #-}

module reflection_values where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)

------------------------------------------------------------------------
-- The two quoted functions of strictEquiv in Cubical.Functions.Embedding
-- each match ((E , g) , (eq , p)). The enclosing projection clauses bind
-- nothing. Model the four leaves in the operand's body, with the last
-- leaf at de Bruijn index zero as in reflected_clauses.ml's clause_node.

module ReflectedPairs where
  data Body : Set where
    var : ℕ → Body
    pair : Body → Body → Body
    lam : Body → Body

  -- Only the middle leaves change places. Larger indices belong to
  -- the context in which the operand was quoted.
  swap : ℕ → ℕ
  swap zero = zero
  swap (suc zero) = 2
  swap (suc (suc zero)) = 1
  swap (suc (suc (suc n))) = suc (suc (suc n))

  -- Pass a binder introduced inside the body.
  under : ℕ → ℕ → ℕ
  under zero i = swap i
  under (suc depth) zero = zero
  under (suc depth) (suc i) = suc (under depth i)

  reorder : ℕ → Body → Body
  reorder depth (var i) = var (under depth i)
  reorder depth (pair x y) = pair (reorder depth x) (reorder depth y)
  reorder depth (lam b) = lam (reorder (suc depth) b)

  -- Rebuilding the original pattern gives exactly the quoted output
  -- after reordering. In particular the identity map would fail here.
  output : reorder 0 (pair (pair (var 3) (var 2)) (pair (var 1) (var 0))) ≡
                     pair (pair (var 3) (var 1)) (pair (var 2) (var 0))
  output = refl

  open import Agda.Builtin.Nat using (_<_; _+_)

  local-fixed : ∀ depth i → (i < depth) ≡ true → under depth i ≡ i
  local-fixed zero i ()
  local-fixed (suc depth) zero lt = refl
  local-fixed (suc depth) (suc i) lt rewrite local-fixed depth i lt = refl

  -- Looking up a leaf through arbitrary nested lambdas cannot capture it.
  through-binders : ∀ depth i → under depth (depth + i) ≡ depth + swap i
  through-binders zero i = refl
  through-binders (suc depth) i rewrite through-binders depth i = refl

  outer-fixed : ∀ depth i → under depth (depth + (4 + i)) ≡ depth + (4 + i)
  outer-fixed depth i = through-binders depth (4 + i)

  inverse : ∀ depth i → under depth (under depth i) ≡ i
  inverse zero zero = refl
  inverse zero (suc zero) = refl
  inverse zero (suc (suc zero)) = refl
  inverse zero (suc (suc (suc i))) = refl
  inverse (suc depth) zero = refl
  inverse (suc depth) (suc i) rewrite inverse depth i = refl

  round-trip : ∀ depth b → reorder depth (reorder depth b) ≡ b
  round-trip depth (var i) rewrite inverse depth i = refl
  round-trip depth (pair x y)
    rewrite round-trip depth x | round-trip depth y = refl
  round-trip depth (lam b) rewrite round-trip (suc depth) b = refl

  -- Keep the type of each leaf when comparing lookups across telescopes.
  data Entry : Set₁ where
    entry : {A : Set} → A → Entry

  slots : Entry → Entry → Entry → Entry → (ℕ → Entry) → ℕ → Entry
  slots a b c d outer zero = d
  slots a b c d outer (suc zero) = c
  slots a b c d outer (suc (suc zero)) = b
  slots a b c d outer (suc (suc (suc zero))) = a
  slots a b c d outer (suc (suc (suc (suc i)))) = outer i

  -- Also check the actual pattern lambdas on dependent pairs. Both
  -- middle fields depend on the first. The last depends on all three.
  module Dependent (E : Set) (G Q : E → Set)
                   (P : (e : E) → G e → Q e → Set) where
    open import Agda.Builtin.Sigma using (fst; snd)

    Source Target : Set
    Source = Σ (Σ E G) λ eg → Σ (Q (fst eg)) λ q → P (fst eg) (snd eg) q
    Target = Σ (Σ E Q) λ eq → Σ (G (fst eq)) λ g → P (fst eq) g (snd eq)

    forward : Source → Target
    forward = λ ((e , g) , (q , p)) → ((e , q) , (g , p))

    backward : Target → Source
    backward = λ ((e , q) , (g , p)) → ((e , g) , (q , p))

    section : ∀ y → forward (backward y) ≡ y
    section y = refl

    retraction : ∀ x → backward (forward x) ≡ x
    retraction x = refl

    source : Source → (ℕ → Entry) → ℕ → Entry
    source ((e , g) , (q , p)) = slots (entry e) (entry g) (entry q) (entry p)

    target : Target → (ℕ → Entry) → ℕ → Entry
    target ((e , q) , (g , p)) = slots (entry e) (entry q) (entry g) (entry p)

    -- Reading the result at i gives the original entry at the permuted
    -- index, including the type of p and every slot outside the pattern.
    lookup-forward : ∀ x outer i →
      target (forward x) outer i ≡ source x outer (swap i)
    lookup-forward x outer zero = refl
    lookup-forward x outer (suc zero) = refl
    lookup-forward x outer (suc (suc zero)) = refl
    lookup-forward x outer (suc (suc (suc zero))) = refl
    lookup-forward x outer (suc (suc (suc (suc i)))) = refl

    lookup-backward : ∀ y outer i →
      source (backward y) outer i ≡ target y outer (swap i)
    lookup-backward y outer i
      rewrite lookup-forward (backward y) outer (swap i) | inverse 0 i = refl
